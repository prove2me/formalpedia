-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.star_wC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:02:53.473983+00:00
-- url     : https://prove2.me/submissions/653b4374-44fd-4cde-87e0-f4f09f0871d3

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_06.hex_a8.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_conj_two
import Theorems.hex_9f.hex_06.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_coordinate_polynomial_monic
import Theorems.hex_6d.hex_b3.Thm_Formalism_FourierDecayAlt_P_Mx5_conj_two
import Theorems.hex_91.hex_0d.Thm_Formalism_FourierDecayAlt_P_Mx5_coordinate_polynomial_monic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open  Formalism.FourierDecayAlt Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D5
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.D5
theorem _root_.solution (π : Ty P) (Y : ℂ) : star (wC P π Y) = wC P π (star Y) := by
  have h1 : (wNum P π).map (starRingEnd ℂ) = wNum P π := by
    simp [wNum, qP, Polynomial.map_sum, Polynomial.map_prod, conj_two]
  have h2 : (coordinatePolynomial P π).map (starRingEnd ℂ) = coordinatePolynomial P π := by simp [coordinatePolynomial, Polynomial.map_prod]
  have h3 : (wNum P π /ₘ coordinatePolynomial P π).map (starRingEnd ℂ) = wNum P π /ₘ coordinatePolynomial P π := by
    rw [Polynomial.map_divByMonic _ (coordinate_polynomial_monic P π), h1, h2]
  show (starRingEnd ℂ) ((wNum P π /ₘ coordinatePolynomial P π).eval Y) = (wNum P π /ₘ coordinatePolynomial P π).eval ((starRingEnd ℂ) Y)
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, h3]
end Formalism.FourierDecayAlt.P.MAx1.D5
