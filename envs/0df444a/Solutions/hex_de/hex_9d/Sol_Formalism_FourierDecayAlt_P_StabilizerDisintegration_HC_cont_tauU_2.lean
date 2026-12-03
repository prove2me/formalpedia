-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC.cont_tauU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:35:09.908264+00:00
-- url     : https://prove2.me/submissions/9d8ad8b5-7bc3-4728-b274-ed7d467d22a2

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Theorems.hex_9f.hex_3f.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_det_UT
import Theorems.hex_c1.hex_70.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_mX_eq
import Theorems.hex_e6.hex_b0.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_cont_mXa
import Theorems.hex_38.hex_df.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_cont_nEich
import Theorems.hex_61.hex_97.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_sub_upper_mem
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_6f.hex_cf.Thm_PI_StabPairsW_det_UT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) :
    Continuous fun u : G.UT (r + 1) → ℂ => C2.tauM k r z (G.upper u) := by
  have hup : Continuous (G.upper (d := r + 1)) := Formalism.FourierDecayAlt.P.Dx2.SL.cont_upper
  have e : (fun u : G.UT (r + 1) → ℂ => C2.tauM k r z (G.upper u)) = fun u =>
      C2.nEich k r z (fun a => G.upper u a.castSucc (Fin.last r)) *
        mXa k r ((G.upper u).submatrix Fin.castSucc Fin.castSucc) := by
    funext u
    unfold C2.tauM
    rw [mX_eq (det_UT (sub_upper_mem u))]
  rw [e]
  refine ((cont_nEich z).comp ?_).matrix_mul (cont_mXa.comp ?_)
  · exact continuous_pi fun a => (continuous_apply_apply _ _).comp hup
  · exact hup.matrix_submatrix _ _
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
