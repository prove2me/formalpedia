-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.Sm.cd_gPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:53:34.183805+00:00
-- url     : https://prove2.me/submissions/391e44a5-3a55-47fb-9b1d-6341df735513

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_1c.hex_b0.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_normSq
import Theorems.hex_c3.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_submatrix
import Theorems.hex_51.hex_ad.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_det
import Theorems.hex_4d.hex_91.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_of
import Theorems.hex_29.hex_b9.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_detZ
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {r : ℕ} (T T' : ℝ)
variable (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T') (hU : 0 < gPoly (T * T') (Matrix.of Z0))
include hT hT' hU
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => gPoly (T * T') (Matrix.of Z)) Z0 := by
  unfold gPoly
  exact (cd_normSq (cd_detZ T T' Z0 hT hT' hU)).sub
    (contDiffAt_const.mul (cd_normSq (cd_det (ms_submatrix (ms_of Z0) _ _))))
end Formalism.FourierDecayAlt.P.PBI.Sm
