-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry.kap_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:06:23.442454+00:00
-- url     : https://prove2.me/submissions/4d6086bd-4095-4758-98da-e8ecc2c065c2

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_06.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_sc
import Theorems.hex_79.hex_ea.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_kap_comm_sc
import Theorems.hex_81.hex_46.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_ops_sc
import Theorems.hex_a5.hex_95.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_mem_Cen
import Theorems.hex_28.hex_6a.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_sc
import Theorems.hex_4a.hex_c9.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_comm_sc
import Theorems.hex_17.hex_af.Thm_Formalism_FourierDecayAlt_P_Mx8_mem_Cen
import Theorems.hex_1a.hex_96.Thm_Formalism_FourierDecayAlt_P_Mx8_ops_sc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open  Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt Matrix Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
theorem _root_.solution (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (i : Fin P.r) (f : Ty P → ℂ) : kap P D f ∈ Cen P D i := by
  rw [mem_Cen]
  intro g hg
  obtain ⟨w, rfl⟩ := ops_sc P D i g hg
  exact (kap_comm_sc P D f w).symm
end Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
