-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.PC.isPoly_QQr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:23:07.842155+00:00
-- url     : https://prove2.me/submissions/7da16f41-eb71-4f48-9dc5-3de3d9b69cd1

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_4b.hex_34.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_isPoly_diagonal_entry
import Theorems.hex_41.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_isPoly_t21
import Theorems.hex_98.hex_4c.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_isPoly_upper_right_entry
import Theorems.hex_8b.hex_d8.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_isPoly_upper_left_entry
import Theorems.hex_86.hex_3f.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_diagonal_entry
import Theorems.hex_39.hex_23.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_t21
import Theorems.hex_68.hex_40.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_upper_left_entry
import Theorems.hex_9b.hex_d6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_upper_right_entry
import Theorems.hex_fd.hex_57.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_diagonal_entry
import Theorems.hex_0c.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_t21
import Theorems.hex_cf.hex_d2.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_upper_left_entry
import Theorems.hex_d8.hex_bb.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_upper_right_entry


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.PC
open Matrix Finset Polynomial  Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.W
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.PC
theorem _root_.solution (i j : Fin 2) : IsPoly fun Y => QQr P D Y i j := by
  fin_cases i <;> fin_cases j
  · exact isPoly_upper_left_entry P D
  · exact isPoly_upper_right_entry P D
  · exact isPoly_t21 P D
  · exact isPoly_diagonal_entry P D
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.PC
