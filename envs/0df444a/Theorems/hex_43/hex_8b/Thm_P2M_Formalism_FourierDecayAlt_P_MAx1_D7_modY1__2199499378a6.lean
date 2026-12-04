-- Prove2me | Theorems.hex_43.hex_8b.Thm_P2M_Formalism_FourierDecayAlt_P_MAx1_D7_modY1__2199499378a6
-- name    : P2M_Formalism_FourierDecayAlt_P_MAx1_D7_modY1__2199499378a6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:55:03.344637+00:00
-- url     : https://prove2.me/theorems/438b4466-f24f-586f-ac23-9fe5ef47a3e7
-- title:
--   P2 M Formalism Fourier Decay Alt P MAx1 D7 mod Y1  2199499378a6: P2 M Formalism Fourier Decay Alt P MAx1 D7 mod Y1  2199499378a6
-- statement:
--   The P2 M Formalism Fourier Decay Alt P MAx1 D7 mod Y1  2199499378a6 construction uses the P2 M Formalism Fourier Decay Alt P MAx1 D7 mod Y1  2199499378a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L4849-L4863
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L4849-L4863

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_0d.hex_11.Thm_P2M_Formalism_FourierDecayAlt_P_Mx7_modY1__87e636a5f50a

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

theorem P2M_Formalism_FourierDecayAlt_P_MAx1_D7_modY1__2199499378a6 (hSc : SSScalar) (hSh : SSShift) (hR : RhoUp) (hLF : LevFns) (hLNs : LevNabs) (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (Y : ℂ)
    (h0 : ∀ π, xC P π Y ≠ 0) (h1 : ∀ π, xC P π (Y + 1) ≠ 0) :
    mA P D (Y + 1) * t22 P D Y = t22 P D Y * mA P D Y := by sorry

alias «Formalism».«FourierDecayAlt».«P».«MAx1».«D7».«modY1'» := P2M_Formalism_FourierDecayAlt_P_MAx1_D7_modY1__2199499378a6
