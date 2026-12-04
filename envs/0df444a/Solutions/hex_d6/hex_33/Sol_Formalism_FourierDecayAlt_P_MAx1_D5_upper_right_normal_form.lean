-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.upper_right_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:12:49.30368+00:00
-- url     : https://prove2.me/submissions/6ac9a33a-4b26-4556-9985-0995c77ae1ec

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_70.hex_92.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_x_sm
import Theorems.hex_ae.hex_88.Thm_P2M_Formalism_FourierDecayAlt_P_MAx1_D5_gxg__2be5fdfcfee0
import Theorems.hex_d5.hex_a1.Thm_Formalism_FourierDecayAlt_P_Mx5_x_sm
import Theorems.hex_aa.hex_a7.Thm_P2M_Formalism_FourierDecayAlt_P_Mx5_gxg__a708469c7be0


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
theorem _root_.solution (Y : ℂ) (hx : ∀ π, xC P π Y ≠ 0) : t12 P D Y = t22 P D Y * mA P D Y := by
  rw [t12, t22, mA, mul_add, gxg', x_sm P D Y hx]
end Formalism.FourierDecayAlt.P.MAx1.D5
