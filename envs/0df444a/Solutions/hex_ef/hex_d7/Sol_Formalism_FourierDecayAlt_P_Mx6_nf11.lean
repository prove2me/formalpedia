-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx6.nf11
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T21:02:28.842798+00:00
-- url     : https://prove2.me/submissions/e95af9ae-1318-4296-afed-86a9cfce7da9

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Theorems.hex_c3.hex_e2.Thm_Formalism_FourierDecayAlt_P_Mx6_lA_eq
import Theorems.hex_5c.hex_da.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_wC_eq
import Theorems.hex_a7.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx6_L4_xLam
import Theorems.hex_2c.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L4_upper_sum_mul_lambda
import Theorems.hex_53.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx6_absN
import Theorems.hex_cd.hex_91.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_G
import Theorems.hex_bd.hex_86.Thm_Formalism_FourierDecayAlt_P_Mx6_nf12
import Theorems.hex_e6.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx6_coordinate_commute_raising_constant
import Theorems.hex_28.hex_12.Thm_Formalism_FourierDecayAlt_P_Mx6_S12_commute_GGinv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx6
open Matrix Finset Polynomial Formalism.FourierDecayAlt.M
noncomputable section
variable (P : Par)
namespace Formalism.FourierDecayAlt.P.Mx6
theorem _root_.solution (hN : SSNorm) (hP : P.OK) {u : ℂ} (hu : Good P u) :
    t11 P u = dA P u + mt P u * t22 P u * lA P u := by
  rw [← nf12 P hu, t12, lA_eq, absN _ _ _ _ _ _ _ (coordinate_commute_raising_constant P u u) (kap_G P _) (S12_commute_GGinv P u), L4.xLam P hu,
    L4.upper_sum_mul_lambda P hP hu hN, t11, mul_add]
  have e : ggiA P * (kap P fun π => wC P π u) = dA P u + ggiA P * kap P fun π =>
      ∑ l ∈ Icc 1 (P.k - 1), ((Nrm P l π : ℝ) : ℂ) * xEx P {l} π u / (u + (rho P π l : ℂ) + 1) := by
    rw [dA, ← mul_smul_comm, ← map_smul, ← mul_add, ← map_add]
    congr 2
    funext π
    rw [WB.wC_eq P hP π u hu]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  rw [e]
  abel
end Formalism.FourierDecayAlt.P.Mx6
