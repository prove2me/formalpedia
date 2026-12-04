-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.Ns_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:00:05.578125+00:00
-- url     : https://prove2.me/submissions/32a93d7a-d985-4d1e-98a5-59c43897f8f5

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_db.hex_97.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_abs_Nsc
import Theorems.hex_cd.hex_2c.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_zeta_mem_function_algebra
import Theorems.hex_b2.hex_f0.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_mem_zb
import Theorems.hex_68.hex_05.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_fcomm
import Theorems.hex_d4.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_gG__d437b8
import Theorems.hex_26.hex_67.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_g_def
import Theorems.hex_9d.hex_16.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Ns_zb
import Theorems.hex_e2.hex_fe.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_nabla_star_gamma_inv_comm
import Theorems.hex_f6.hex_6e.Thm_Formalism_FourierDecayAlt_P_Fr8_fcomm
import Theorems.hex_5b.hex_7a.Thm_Formalism_FourierDecayAlt_P_Mx6_Ns_zb
import Theorems.hex_b6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_abs_Nsc
import Theorems.hex_64.hex_88.Thm_Formalism_FourierDecayAlt_P_Mx6_fcomm
import Theorems.hex_98.hex_2a.Thm_Formalism_FourierDecayAlt_P_Mx6_gG
import Theorems.hex_36.hex_de.Thm_Formalism_FourierDecayAlt_P_Mx6_g_def
import Theorems.hex_e3.hex_52.Thm_Formalism_FourierDecayAlt_P_Mx6_mem_zb
import Theorems.hex_27.hex_a8.Thm_Formalism_FourierDecayAlt_P_Mx6_nabla_star_gamma_inv_comm
import Theorems.hex_ec.hex_87.Thm_Formalism_FourierDecayAlt_P_Mx6_zeta_mem_function_algebra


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
theorem _root_.solution : nabsA P D * cc P D = cc P D * nabsA P D + (P.TT : ℂ) • (ggiA P D * ggiA P D) :=
  abs_Nsc _ _ _ _ _ _ (g_def P D) (gG P D) (Ns_zb P D) (nabla_star_gamma_inv_comm P D) (fcomm P D (mem_zb P D) (zeta_mem_function_algebra P D))
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
