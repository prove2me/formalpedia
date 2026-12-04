-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.qQNormal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:40:25.146872+00:00
-- url     : https://prove2.me/submissions/80211c20-891c-44a0-8223-d710b36e8244

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_ca.hex_79.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_lower_left_normal_form
import Theorems.hex_d6.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_upper_right_normal_form
import Theorems.hex_10.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_upper_left_normal_form
import Theorems.hex_43.hex_3e.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_mA_star
import Theorems.hex_69.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx5_lower_left_normal_form
import Theorems.hex_01.hex_0b.Thm_Formalism_FourierDecayAlt_P_Mx5_mA_star
import Theorems.hex_21.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx5_upper_left_normal_form
import Theorems.hex_b9.hex_a7.Thm_Formalism_FourierDecayAlt_P_Mx5_upper_right_normal_form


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
theorem _root_.solution (hN : SSNorm) : QQNormal := by
  intro P D _ hP Y hx
  exact ⟨lower_left_normal_form P D Y hx, upper_right_normal_form P D Y hx,
    fun hx1 => upper_left_normal_form P D hP (fun l hl => (hN P D hP l hl).1) Y hx hx1, mA_star P D Y⟩
end Formalism.FourierDecayAlt.P.MAx1.D5
