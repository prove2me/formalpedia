-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.comm_eu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:01:42.766006+00:00
-- url     : https://prove2.me/submissions/0c24ab56-3e00-4322-968d-f11d1903d5e4

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_d9.hex_da.Thm_Formalism_FourierDecayAlt_P_MAx1_mulOp_zero
import Theorems.hex_b5.hex_13.Thm_Formalism_FourierDecayAlt_P_MAx1_eulerMul
import Theorems.hex_3a.hex_a1.Thm_Formalism_FourierDecayAlt_P_Mx2_eulerMul
import Theorems.hex_d8.hex_48.Thm_Formalism_FourierDecayAlt_P_Mx4_eulerMul
import Theorems.hex_6d.hex_36.Thm_Formalism_FourierDecayAlt_P_Mx4_mulOp_zero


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
variable {r : ℕ} (D : DAlg r)
variable {D} {TT : ℝ} (hL : D.Laws TT)
include hL
namespace Formalism.FourierDecayAlt.P.MAx1
theorem _root_.solution (v w : M.Var r) (f : D.R) (h : D.ev v f = 0) :
    D.ev v * (D.mulOp f * D.ev w) = (D.mulOp f * D.ev w) * D.ev v := by
  rw [← mul_assoc, eulerMul hL, h, mulOp_zero, add_zero, mul_assoc, mul_assoc, hL.comm]
end Formalism.FourierDecayAlt.P.MAx1
