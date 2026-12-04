-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.qQLeading
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:23:59.449361+00:00
-- url     : https://prove2.me/submissions/08f70ca7-936a-43dd-bee6-7eb392612b61

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_f2.hex_eb.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_leading_coeff_t22
import Theorems.hex_85.hex_d8.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_leading_term_lower_left
import Theorems.hex_54.hex_ad.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_leading_coeff_t12
import Theorems.hex_33.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_leading_coeff_t11
import Theorems.hex_8d.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx5_leading_coeff_t11
import Theorems.hex_2e.hex_e5.Thm_Formalism_FourierDecayAlt_P_Mx5_leading_coeff_t12
import Theorems.hex_87.hex_9a.Thm_Formalism_FourierDecayAlt_P_Mx5_leading_coeff_t22
import Theorems.hex_14.hex_21.Thm_Formalism_FourierDecayAlt_P_Mx5_leading_term_lower_left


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
theorem _root_.solution : QQLeading := by
  intro P D _ hP
  have hk := hP.k_pos
  obtain ⟨a11, h11⟩ := leading_coeff_t11 P D hP
  obtain ⟨a12, h12⟩ := leading_coeff_t12 P D hk
  obtain ⟨a21, h21⟩ := leading_term_lower_left P D hk
  obtain ⟨a22, h22⟩ := leading_coeff_t22 P D
  exact ⟨a11, a12, a21, a22, fun Y => ⟨h11 Y, by rw [h12 Y, smul_neg], by rw [h21 Y, smul_neg], h22 Y⟩⟩
end Formalism.FourierDecayAlt.P.MAx1.D5
