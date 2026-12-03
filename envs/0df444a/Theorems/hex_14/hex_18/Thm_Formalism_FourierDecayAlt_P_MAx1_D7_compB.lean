-- Prove2me | Theorems.hex_14.hex_18.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_compB
-- name    : Formalism.FourierDecayAlt.P.MAx1.D7.compB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:54:57.180051+00:00
-- url     : https://prove2.me/theorems/1418e67e-dde3-5d25-a620-442f2b9a6e31
-- title:
--   D7: comp B
-- statement:
--   The D7 construction uses the comp B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L3808-L3835
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L3808-L3835

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_c0.hex_01.Thm_Formalism_FourierDecayAlt_P_Mx7_compB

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

theorem Formalism.FourierDecayAlt.P.MAx1.D7.compB (hSc : SSScalar) (hSh : SSShift) (hN : NabSS) (hR : RhoUp) (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (u v : ℂ) (l : ℕ)
    (hl : l ∈ Icc 1 (P.k - 1)) :
    (ggA P D * xA P D u * l0A P D u) * (SS P D l * kap P D fun π => xEx P {l} π v) +
      (SS P D l * kap P D fun π => xEx P {l} π u) * (ggA P D * xA P D v * l0A P D v) =
    (ggA P D * xA P D v * l0A P D v) * (SS P D l * kap P D fun π => xEx P {l} π u) +
      (SS P D l * kap P D fun π => xEx P {l} π v) * (ggA P D * xA P D u * l0A P D u) := by sorry
