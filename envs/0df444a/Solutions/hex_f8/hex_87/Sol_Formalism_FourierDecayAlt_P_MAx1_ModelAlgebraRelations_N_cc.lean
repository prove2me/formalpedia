-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.N_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:59:51.13515+00:00
-- url     : https://prove2.me/submissions/21929bcb-eed6-4be0-a047-e9715d5ee946

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_fa.hex_b0.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_abs_Nc
import Theorems.hex_b2.hex_f0.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_mem_zb
import Theorems.hex_be.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_mem_G
import Theorems.hex_68.hex_05.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_fcomm
import Theorems.hex_df.hex_d3.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_N_zb
import Theorems.hex_cd.hex_fe.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_nabla_star_gamma_relations
import Theorems.hex_f6.hex_6e.Thm_Formalism_FourierDecayAlt_P_Fr8_fcomm
import Theorems.hex_6e.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx6_N_zb
import Theorems.hex_83.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx6_abs_Nc
import Theorems.hex_64.hex_88.Thm_Formalism_FourierDecayAlt_P_Mx6_fcomm
import Theorems.hex_e0.hex_42.Thm_Formalism_FourierDecayAlt_P_Mx6_mem_G
import Theorems.hex_e3.hex_52.Thm_Formalism_FourierDecayAlt_P_Mx6_mem_zb
import Theorems.hex_70.hex_2e.Thm_Formalism_FourierDecayAlt_P_Mx6_nabla_star_gamma_relations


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
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
theorem _root_.solution : nabA P D * cc P D = cc P D * nabA P D - cc P D * cc P D :=
  abs_Nc _ _ _ (N_zb P D) (nabla_star_gamma_relations P D) (fcomm P D (mem_G P D) (mem_zb P D))
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
