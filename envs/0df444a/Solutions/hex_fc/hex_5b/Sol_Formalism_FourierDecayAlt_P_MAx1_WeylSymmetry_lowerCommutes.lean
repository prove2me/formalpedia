-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry.lowerCommutes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:53:43.065462+00:00
-- url     : https://prove2.me/submissions/d7403755-af9b-4719-a820-e9701ad6d0c3

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_53.hex_99.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_commutes_of_ent
import Theorems.hex_f2.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_QQlev_ent
import Theorems.hex_2a.hex_01.Thm_Formalism_FourierDecayAlt_P_Mx8_QQlev_ent
import Theorems.hex_af.hex_b5.Thm_Formalism_FourierDecayAlt_P_Mx8_commutes_of_ent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open  Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt Matrix Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
theorem _root_.solution : LowerCommutes :=
  fun P D _ l i => commutes_of_ent P D i _ (QQlev_ent P D l i)
end Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
