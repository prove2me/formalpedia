-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L3.Lam3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:39:34.918913+00:00
-- url     : https://prove2.me/submissions/094c424b-7f34-49d0-9509-45399e94c552

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_8d.hex_17.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_FF_pair
import Theorems.hex_66.hex_5c.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_sum_antisymm
import Theorems.hex_71.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_FF_pair
import Theorems.hex_59.hex_e7.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_sum_antisymm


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L3
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L3
theorem _root_.solution (hC : SSComm) (hP : P.OK) (u v : ℂ) (hu : Good P u) (hv : Good P v) :
    (u - v) • (abelian₂ P D u * abelian₂ P D v - abelian₂ P D v * abelian₂ P D u) = (abelian₂ P D u - abelian₂ P D v) * (abelian₂ P D u - abelian₂ P D v) := by
  have h := sum_antisymm (Icc 1 (P.k - 1)) (fun i j => FF P D i j u v)
    (fun i hi j hj => FF_pair P D hC hP hi hj u v hu hv)
  rw [← sub_eq_zero, ← h]
  unfold abelian₂ FF
  simp only [← Finset.sum_sub_distrib, Finset.sum_mul_sum, Finset.smul_sum]
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L3
