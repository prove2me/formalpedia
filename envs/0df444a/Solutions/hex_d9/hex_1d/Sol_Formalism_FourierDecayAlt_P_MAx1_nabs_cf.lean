-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.nabs_cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:21:48.897955+00:00
-- url     : https://prove2.me/submissions/64ea38fc-2568-43a4-86b0-df6a4bbae7fb

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_32.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_zero
import Theorems.hex_f9.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx1_nabsE_fn
import Theorems.hex_d1.hex_ad.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_zero
import Theorems.hex_2d.hex_75.Thm_Formalism_FourierDecayAlt_P_Mx2_nabsE_fn
import Theorems.hex_0c.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_zero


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
theorem _root_.solution (a : ℝ) (f fb : D.R) (h1 : D.ev M.vzb f = 0) (h2 : D.ev M.vz fb = 0) :
    nabsE D a TT * D.fnP f fb = D.fnP f fb * nabsE D a TT := by
  rw [nabsE_fn hL, h1, h2, mul_zero, mul_zero, multiplierPair_zero, sub_zero]
end Formalism.FourierDecayAlt.P.MAx1
