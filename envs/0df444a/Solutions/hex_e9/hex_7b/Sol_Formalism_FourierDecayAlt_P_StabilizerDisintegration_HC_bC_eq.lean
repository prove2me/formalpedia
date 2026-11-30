-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC.bC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:45:42.187856+00:00
-- url     : https://prove2.me/submissions/d7dd6701-7ccc-4d07-894a-ab71177b6998

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Theorems.hex_64.hex_51.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_upper_mem
import Theorems.hex_75.hex_6b.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_UT_mul
import Theorems.hex_7f.hex_64.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_inv_GV
import Theorems.hex_ed.hex_ba.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_uMap_UT
import Theorems.hex_f2.hex_a5.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_tau_N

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
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {a : B.Mat k r} (ha : a ∈ Nset k r)
    (u : G.UT (r + 1) → ℂ) :
    bC z a u = (C2.tauM k r z (C2.uMap k r z a * G.upper u))⁻¹ * a * C2.tauM k r z (G.upper u) := by
  have hT := tau_N hz (UT_mul (uMap_UT hz ha) (upper_mem u))
  rw [inv_GV hT.1]; rfl
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
