-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.upper_shift_commute_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:01:36.646751+00:00
-- url     : https://prove2.me/submissions/95e8e64c-7998-43a8-8736-e6691770ac9f

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_26.hex_16.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_mul
import Theorems.hex_54.hex_ff.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_xEx_up
import Theorems.hex_a4.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_fac_ne
import Theorems.hex_26.hex_cd.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_mul
import Theorems.hex_14.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_rho_up
import Theorems.hex_a3.hex_55.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_xEx_up
import Theorems.hex_85.hex_fd.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_xC_eq
import Theorems.hex_7a.hex_45.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_xEx_up
import Theorems.hex_3f.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_rho_up
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_absUX
import Theorems.hex_2b.hex_72.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_mul
import Theorems.hex_0b.hex_a2.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_shS
import Theorems.hex_1e.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_fac_ne
import Theorems.hex_4b.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_fac_ne
import Theorems.hex_43.hex_1c.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_mul
import Theorems.hex_d6.hex_d2.Thm_Formalism_FourierDecayAlt_P_Mx5_xEx_up
import Theorems.hex_fb.hex_7f.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_mul
import Theorems.hex_aa.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx6_rho_up
import Theorems.hex_f4.hex_7c.Thm_Formalism_FourierDecayAlt_P_Mx6_xEx_up
import Theorems.hex_6a.hex_24.Thm_Formalism_FourierDecayAlt_P_Mx7_absUX
import Theorems.hex_a8.hex_df.Thm_Formalism_FourierDecayAlt_P_Mx7_fac_ne
import Theorems.hex_a1.hex_14.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_mul
import Theorems.hex_04.hex_e5.Thm_Formalism_FourierDecayAlt_P_Mx7_rho_up
import Theorems.hex_60.hex_93.Thm_Formalism_FourierDecayAlt_P_Mx7_shS
import Theorems.hex_49.hex_30.Thm_Formalism_FourierDecayAlt_P_Mx7_xC_eq
import Theorems.hex_c9.hex_7b.Thm_Formalism_FourierDecayAlt_P_Mx7_xEx_up


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D7
open  Formalism.FourierDecayAlt Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
namespace Formalism.FourierDecayAlt.P.MAx1.D7
theorem _root_.solution (hSh : SSShift) (hR : RhoUp) (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (Y : ℂ) (h0 : ∀ π, xC P π Y ≠ 0)
    (h1 : ∀ π, xC P π (Y + 1) ≠ 0) : Um P D (Y + 1) * xA P D Y = xA P D Y * Um P D Y := by
  unfold Um
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have s1 : (kap P D fun π => xEx P {j} π Y * (Y + 1 + (rho P π j : ℂ))) * star (SS P D j) = star (SS P D j) * xA P D Y :=
    (shS hSh P D j _ _ (fun π π' hU => by
      show xC P π' Y = xEx P {j} π Y * (Y + 1 + (rho P π j : ℂ))
      rw [xC_eq P π' Y j hj, xEx_up hR P j π π' hU {j} (Finset.mem_singleton_self j), rho_up hR P j hj π π' hU]
      push_cast; ring)).symm
  have s2 : (kap P D fun π => (Y + 1 + (rho P π j : ℂ))⁻¹) * (kap P D fun π => xEx P {j} π Y * (Y + 1 + (rho P π j : ℂ))) =
      kap P D fun π => xEx P {j} π Y :=
    kap_mul P D _ _ _ (fun π => by
      show (Y + 1 + (rho P π j : ℂ))⁻¹ * (xEx P {j} π Y * (Y + 1 + (rho P π j : ℂ))) = xEx P {j} π Y
      have := fac_ne P π (Y + 1) j hj (h1 π)
      field_simp)
  have s3 : xA P D Y * (kap P D fun π => (Y + (rho P π j : ℂ))⁻¹) = kap P D fun π => xEx P {j} π Y :=
    kap_mul P D _ _ _ (fun π => by
      show xC P π Y * (Y + (rho P π j : ℂ))⁻¹ = xEx P {j} π Y
      have := fac_ne P π Y j hj (h0 π)
      rw [xC_eq P π Y j hj]; field_simp)
  exact absUX _ _ _ _ _ _ s1 s2 s3
end Formalism.FourierDecayAlt.P.MAx1.D7
