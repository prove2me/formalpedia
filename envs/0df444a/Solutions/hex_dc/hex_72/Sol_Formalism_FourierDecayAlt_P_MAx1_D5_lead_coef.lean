-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.lead_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:53:42.712341+00:00
-- url     : https://prove2.me/submissions/96e4fd9f-6152-4217-bf27-4844caa40c38

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_14.hex_bf.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_const
import Theorems.hex_91.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_gg_ggi
import Theorems.hex_9c.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_gg_def
import Theorems.hex_15.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_gg_z_ggi
import Theorems.hex_16.hex_1e.Thm_Formalism_FourierDecayAlt_P_Mx5_gg_def
import Theorems.hex_b4.hex_35.Thm_Formalism_FourierDecayAlt_P_Mx5_gg_ggi
import Theorems.hex_65.hex_32.Thm_Formalism_FourierDecayAlt_P_Mx5_gg_z_ggi
import Theorems.hex_13.hex_41.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open  Formalism.FourierDecayAlt Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D5
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.D5
theorem _root_.solution : ggiA P D * (kap P D fun _ => -((P.T : ℂ) * P.T')) +
    ggA P D * 1 * -(zA P D * ggiA P D) * -(zbA P D * ggiA P D) = 1 := by
  have e : ggA P D * 1 * -(zA P D * ggiA P D) * -(zbA P D * ggiA P D) = zA P D * zbA P D * ggiA P D := by
    rw [mul_one, mul_neg (ggA P D), gg_z_ggi, neg_mul_neg, mul_assoc]
  rw [e, kap_const, ← Algebra.commutes, ← add_mul]
  have h : algebraMap ℂ (A P D) (-((P.T : ℂ) * P.T')) + zA P D * zbA P D = ggA P D := by
    rw [gg_def, map_neg, Par.TT]; push_cast; abel
  rw [h, gg_ggi]
end Formalism.FourierDecayAlt.P.MAx1.D5
