-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.levelExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:07:14.444227+00:00
-- url     : https://prove2.me/submissions/d9164b4d-c4b3-4ca7-a493-3e7a66062149

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_81.hex_8d.Thm_Formalism_FourierDecayAlt_P_MAx1_levNab
import Theorems.hex_55.hex_31.Thm_Formalism_FourierDecayAlt_P_MAx1_levNabs
import Theorems.hex_dd.hex_16.Thm_Formalism_FourierDecayAlt_P_MAx1_levPP
import Theorems.hex_e1.hex_13.Thm_Formalism_FourierDecayAlt_P_MAx1_levP
import Theorems.hex_07.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx1_levPb
import Theorems.hex_87.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx1_levFns
import Theorems.hex_36.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx1_levelAssemble
import Theorems.hex_8c.hex_b5.Thm_Formalism_FourierDecayAlt_P_Mx2_levFns
import Theorems.hex_01.hex_99.Thm_Formalism_FourierDecayAlt_P_Mx2_levNab
import Theorems.hex_48.hex_94.Thm_Formalism_FourierDecayAlt_P_Mx2_levNabs
import Theorems.hex_e5.hex_20.Thm_Formalism_FourierDecayAlt_P_Mx2_levP
import Theorems.hex_9c.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx2_levPP
import Theorems.hex_c7.hex_6a.Thm_Formalism_FourierDecayAlt_P_Mx2_levPb
import Theorems.hex_da.hex_6d.Thm_Formalism_FourierDecayAlt_P_Mx2_levelAssemble
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1
open Formalism.FourierDecayAlt Finset Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [hF : Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1
theorem _root_.solution : LevelExists := levelAssemble levFns levP levPb levPP levNab levNabs
end Formalism.FourierDecayAlt.P.MAx1
