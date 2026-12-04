-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.isPoly_xEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:01:45.579449+00:00
-- url     : https://prove2.me/submissions/cc0473ba-302c-4b51-8f4a-f6ebbced7783

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_52.hex_ec.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_isPoly_kap
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_27.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_isPoly_kap
import Theorems.hex_10.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_xEx_poly
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_e0.hex_41.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_kap
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_74.hex_42.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_kap
import Theorems.hex_b6.hex_92.Thm_Formalism_FourierDecayAlt_P_Mx7_xEx_poly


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
open  Formalism.FourierDecayAlt Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
namespace Formalism.FourierDecayAlt.P.MAx1.D7
theorem _root_.solution (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (ex : Finset ℕ) : IsPoly (fun Y => kap P D fun π => xEx P ex π Y) :=
  (isPoly_kap P D _).congr (fun Y => congrArg (kap P D) (funext fun π => xEx_poly P ex π Y))
end Formalism.FourierDecayAlt.P.MAx1.D7
