-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.N_Lams
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:14:39.689472+00:00
-- url     : https://prove2.me/submissions/77e04be3-e921-4105-a7f2-fe3a1aeae1bf

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_88.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_Lam
import Theorems.hex_81.hex_1e.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_cc_sc
import Theorems.hex_7d.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Lams_sc
import Theorems.hex_bf.hex_e8.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_Ns
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_cz
import Theorems.hex_e9.hex_8b.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Ns_Lam
import Theorems.hex_cb.hex_7d.Thm_Formalism_FourierDecayAlt_P_Mx6_Lams_sc
import Theorems.hex_05.hex_78.Thm_Formalism_FourierDecayAlt_P_Mx6_Ns_Lam
import Theorems.hex_aa.hex_03.Thm_Formalism_FourierDecayAlt_P_Mx6_cc_sc
import Theorems.hex_af.hex_23.Thm_Formalism_FourierDecayAlt_P_Mx6_star_Lam
import Theorems.hex_3f.hex_46.Thm_Formalism_FourierDecayAlt_P_Mx6_star_Ns
import Theorems.hex_d1.hex_49.Thm_Formalism_FourierDecayAlt_P_Mx6_star_cz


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
theorem _root_.solution (hS : NabSS) (u : ℂ) : nabA P D * Lams P D u = Lams P D u * nabA P D + cc P D * Lams P D u := by
  have h := congrArg star (Ns_Lam P D hS (star u))
  rw [star_mul, star_sub, star_mul, star_mul, star_Lam, star_Ns, star_cz] at h
  rw [h, cc_sc, Lams_sc]; abel
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
