-- Prove2me | Theorems.hex_01.hex_cb.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_kap
-- name    : Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.star_kap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:10:57.960154+00:00
-- url     : https://prove2.me/theorems/01cb63e0-e120-5195-b4e9-c07be09ae740
-- title:
--   Model Algebra Relations: star kap
-- statement:
--   The Model Algebra Relations construction uses the star kap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L1774-L1779
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L1774-L1779

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_e4.hex_9f.Thm_Formalism_FourierDecayAlt_P_Mx5_star_kap
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Mx6_star_kap
import Theorems.hex_de.hex_7e.Thm_Formalism_FourierDecayAlt_P_Mx7_star_kap
import Theorems.hex_80.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx8_star_kap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]

theorem Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.star_kap (f : Ty P → ℂ) : star (kap P D f) = kap P D (fun π => star (f π)) := by sorry
